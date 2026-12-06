module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charles Wiame, Claude Oestges, and Luc Vandendorpe, "Stochastic geometry analysis of a
distance-based JT scheme in C-RAN", arXiv:2104.06807 (v1), https://arxiv.org/abs/2104.06807.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Bochner.GilPelaezInversion
public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2104_06807.InterferenceApprox
public import TauCeti.Probability.Distributions.Poisson.Basic

import PaperLib.Analysis.Bochner.KolmogorovInversion
import PaperLib.Probability.Distributions.InfinitelyDivisible.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Mixture.Basic
import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Coverage Probability, Gil–Pelaez Inversion, and Conditional Characteristic Functions

Formalization of Section III (Propositions 3 and 4, equations (11)–(17), and spectral efficiency),
Appendix C (`main.tex` line 514, equations (29)–(30)), and the conditional characteristic
function identities of Appendix D (`main.tex` line 534) of Charles Wiame, Claude Oestges,
and Luc Vandendorpe, *"Stochastic geometry analysis of a distance-based JT scheme in C-RAN"*
(`arXiv:2104.06807v1`).

## Main declarations

* `Papers.arxiv_2104_06807.poissonPMF`, `Papers.arxiv_2104_06807.rrhCountPMF`,
  `Papers.arxiv_2104_06807.userCountPMF`, `Papers.arxiv_2104_06807.hasSum_poissonPMF`,
  `Papers.arxiv_2104_06807.rrhCountPMF_eq_rrhPointProcessLaw_annulus`,
  `Papers.arxiv_2104_06807.userCountPMF_eq_poissonMeasure_annulus`,
  `Papers.arxiv_2104_06807.userCountPMF_eq_userPointProcessLaw_annulus`:
  Poisson cooperative-set node count PMFs $p(n_R)$ and $p(n_U)$ (equations (12)–(13)), exact
  normalization, and bridges to the planar Poisson point process laws on the cooperative annulus.
* `Papers.arxiv_2104_06807.sinr_gt_iff_sub_pos`,
  `Papers.arxiv_2104_06807.spectralEfficiency`,
  `Papers.arxiv_2104_06807.lt_spectralEfficiency_iff`,
  `Papers.arxiv_2104_06807.measureReal_spectralEfficiency_gt`:
  SINR threshold reformulation and spectral efficiency $\mathrm{SE} = \log_2(1 + \mathrm{SINR})$
  tail/CDF identities.
* `Papers.arxiv_2104_06807.gilPelaezTailProb`,
  `Papers.arxiv_2104_06807.gilPelaezTailProb_eq_measureReal_Ioi_add_half`,
  `Papers.arxiv_2104_06807.gilPelaezTailProb_eq_measureReal_Ioi_of_singleton_zero`,
  `Papers.arxiv_2104_06807.gilPelaezTailProb_eq_measureReal_Ioi`,
  `Papers.arxiv_2104_06807.charFun_conv_map_neg_mul`,
  `Papers.arxiv_2104_06807.coverageProbSeries`, `Papers.arxiv_2104_06807.coverageProbGP`,
  `Papers.arxiv_2104_06807.coverageProbSeries_eq_coverageProbGP`:
  Gil–Pelaez tail inversion theorem (including jump points) on $\mathbb{R}$ and coverage
  probability $\mathcal{P}(\theta)$ (Proposition 3, equations (11)–(13) and (30)).
* `Papers.arxiv_2104_06807.annulusRadialMeasure`,
  `Papers.arxiv_2104_06807.map_dist_uniform_annulus_eq_annulusRadialMeasure`,
  `Papers.arxiv_2104_06807.usefulLinkLaw`,
  `Papers.arxiv_2104_06807.map_usefulPower_rayleighFadingLaw`,
  `Papers.arxiv_2104_06807.usefulLinkCF`, `Papers.arxiv_2104_06807.singleInterfUserCF`,
  `Papers.arxiv_2104_06807.condInterfPerUserMeasure`,
  `Papers.arxiv_2104_06807.condInterfRRHMeasure`,
  `Papers.arxiv_2104_06807.servingRRHNetDiffMeasure`,
  `Papers.arxiv_2104_06807.condTotalUsefulDiffMeasure`:
  genuine probability measures, planar-to-polar and Rayleigh-fading pushforward bridges, and
  conditional characteristic functions $\phi_S$, $\phi_T$, $\phi_V$, and
  $\phi_{P_{U'}}(t \mid n_R, n_U)$ (Proposition 4, equations (14)–(17) and (31)–(32)).

## Source correspondence

* Section III (Proposition 3, `main.tex` line 310, equations (11)–(13)) & Appendix C
  (`main.tex` line 514, equations (29)–(30)): `poissonPMF`, `rrhCountPMF`, `userCountPMF`,
  `rrhCountPMF_eq_rrhPointProcessLaw_annulus`, `userCountPMF_eq_poissonMeasure_annulus`,
  `sinr_gt_iff_sub_pos`, `spectralEfficiency`, `gilPelaezTailProb_eq_measureReal_Ioi_add_half`,
  `gilPelaezTailProb_eq_measureReal_Ioi_of_singleton_zero`,
  `gilPelaezTailProb_eq_measureReal_Ioi`, `charFun_conv_map_neg_mul`, `coverageProbSeries`,
  `coverageProbGP`, `coverageProbSeries_eq_coverageProbGP`.
* Section III (Proposition 4, `main.tex` line 362, equations (14)–(17)) & Appendix D
  (`main.tex` line 534):
  `annulusRadialMeasure`, `map_dist_uniform_annulus_eq_annulusRadialMeasure`, `usefulLinkLaw`,
  `map_usefulPower_rayleighFadingLaw`, `usefulLinkCF`, `singleInterfUserCF`,
  `condInterfPerUserMeasure`, `condInterfRRHMeasure`, `phiTCorr`, `phiTPaper`,
  `servingRRHNetDiffMeasure`, `condTotalUsefulDiffMeasure`.

## Formalization Notes

* Equation (29) (`main.tex` line 521) writes $e^{+j t \theta N_0}$ instead of $e^{-j t \theta N_0}$
  as in equation (11) (`main.tex` line 315), and line 526 writes $P_{U'} = P_U - \theta P_{I_2}$
  instead of $P_U - \theta P_{I_1}$ as in line 326.
* Section III (`main.tex` line 338) identifies $\mathcal{P}(2^\theta - 1)$ as the CDF of
  $\mathrm{SE} = \log_2(1 + \mathrm{SINR})$, whereas $\mathcal{P}(2^\theta - 1) =
  \mathbb{P}[\mathrm{SINR} > 2^\theta - 1] = \mathbb{P}[\mathrm{SE} > \theta]$ is the CCDF
  (so the CDF is $1 - \mathcal{P}(2^\theta - 1)$).
* Equation (16) (`main.tex` line 373) writes infinite products over $n'_U$ and $n'_R$ instead of
  expectations (mixtures) weighted by $p(n'_U \mid n_U)$ and $p(n'_R \mid n_R)$, and line 377
  says "$n'_R$ users" instead of "$n'_R$ RRHs". See `Papers/arxiv_2104_06807/Errata.lean` and
  `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_06807

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal EuclideanGeometry NNReal Pointwise Real Topology

/-! ### Poisson Node-Count Probability Mass Functions (`main.tex` eqs. (12)–(13)) -/

section PoissonPMF

/-- Poisson probability mass function $\mathrm{PoPMF}(\mu, n) = \frac{\mu^n}{n!} e^{-\mu}$. -/
def poissonPMF (rate : ℝ) (n : ℕ) : ℝ :=
  rate ^ n / (n.factorial : ℝ) * Real.exp (-rate)

/-- Definitional unfolding of `poissonPMF`. -/
theorem poissonPMF_def (rate : ℝ) (n : ℕ) :
    poissonPMF rate n = rate ^ n / (n.factorial : ℝ) * Real.exp (-rate) := by rfl

/-- Nonnegativity of `poissonPMF` for `0 ≤ rate`. -/
theorem poissonPMF_nonneg {rate : ℝ} (hr : 0 ≤ rate) (n : ℕ) :
    0 ≤ poissonPMF rate n := by
  rw [poissonPMF_def]
  positivity

/-- The Poisson PMF sums to `1` over `ℕ` for every `rate : ℝ`. -/
theorem hasSum_poissonPMF (rate : ℝ) : HasSum (poissonPMF rate) 1 := by
  have hexp : HasSum (fun n : ℕ ↦ rate ^ n / (n.factorial : ℝ)) (Real.exp rate) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp rate
  have hmul := hexp.mul_right (Real.exp (-rate))
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul

/-- Total sum of `poissonPMF` equals `1`. -/
theorem tsum_poissonPMF (rate : ℝ) : ∑' n : ℕ, poissonPMF rate n = 1 :=
  (hasSum_poissonPMF rate).tsum_eq

/-- Summability of `poissonPMF`. -/
theorem summable_poissonPMF (rate : ℝ) : Summable (poissonPMF rate) :=
  (hasSum_poissonPMF rate).summable

/-- Agreement of `poissonPMF` with `ProbabilityTheory.poissonMeasure` singleton mass. -/
theorem poissonPMF_eq_poissonMeasure_real_singleton (rate : ℝ≥0) (n : ℕ) :
    poissonPMF (rate : ℝ) n = (poissonMeasure rate).real {n} := by
  rw [poissonPMF_def, poissonMeasure_real_singleton]
  ring

/-- Cooperative-set RRH count PMF $p(n_R)$ (`main.tex` line 322). -/
def rrhCountPMF (p : CRANParameters) (nR : ℕ) : ℝ :=
  poissonPMF p.rrhMeanCount nR

/-- Definitional unfolding of `rrhCountPMF`. -/
theorem rrhCountPMF_def (p : CRANParameters) (nR : ℕ) :
    rrhCountPMF p nR = poissonPMF p.rrhMeanCount nR := by rfl

/-- Cooperative-set user count PMF $p(n_U)$ (`main.tex` line 323, eq. (13)). -/
def userCountPMF (p : CRANParameters) (nU : ℕ) : ℝ :=
  poissonPMF p.userMeanCount nU

/-- Definitional unfolding of `userCountPMF`. -/
theorem userCountPMF_def (p : CRANParameters) (nU : ℕ) :
    userCountPMF p nU = poissonPMF p.userMeanCount nU := by rfl

/-- Nonnegativity of `rrhCountPMF`. -/
theorem rrhCountPMF_nonneg (p : CRANParameters) (nR : ℕ) : 0 ≤ rrhCountPMF p nR :=
  poissonPMF_nonneg (CRANParameters.rrhMeanCount_pos p).le nR

/-- Nonnegativity of `userCountPMF`. -/
theorem userCountPMF_nonneg (p : CRANParameters) (nU : ℕ) : 0 ≤ userCountPMF p nU :=
  poissonPMF_nonneg (CRANParameters.userMeanCount_pos p).le nU

/-- `rrhCountPMF` sums to `1` over `ℕ`. -/
theorem hasSum_rrhCountPMF (p : CRANParameters) : HasSum (rrhCountPMF p) 1 :=
  hasSum_poissonPMF p.rrhMeanCount

/-- `userCountPMF` sums to `1` over `ℕ`. -/
theorem hasSum_userCountPMF (p : CRANParameters) : HasSum (userCountPMF p) 1 :=
  hasSum_poissonPMF p.userMeanCount

/-- Joint product PMF $(n_R, n_U) \mapsto p(n_R) p(n_U)$ sums to `1` over `ℕ × ℕ`. -/
theorem hasSum_prod_countPMF (p : CRANParameters) :
    HasSum (fun q : ℕ × ℕ ↦ rrhCountPMF p q.1 * userCountPMF p q.2) 1 := by
  have hs := Summable.mul_of_nonneg (hasSum_rrhCountPMF p).summable
    (hasSum_userCountPMF p).summable (rrhCountPMF_nonneg p) (userCountPMF_nonneg p)
  refine hs.hasSum_iff.mpr ?_
  rw [← tsum_mul_tsum_of_summable_norm (hasSum_rrhCountPMF p).summable.norm
    (hasSum_userCountPMF p).summable.norm,
    (hasSum_rrhCountPMF p).tsum_eq, (hasSum_userCountPMF p).tsum_eq, mul_one]

private lemma isPoissonRandomMeasure_measureReal_eq_poissonPMF {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X}
    {Λ : Measure X} (hPRM : IsPoissonRandomMeasure P N Λ) {A : Set X}
    (hA : MeasurableSet A) (hfin : Λ A < ∞) (n : ℕ) :
    P.real {ω | N ω A = n} = poissonPMF (((Λ A).toNNReal : ℝ≥0) : ℝ) n := by
  have hlaw := hPRM.hasLaw hA hfin
  have hmap : P {ω | N ω A = n} = poissonMeasure (Λ A).toNNReal {n} := by
    have heq := congrArg (fun μ : Measure ℝ≥0∞ ↦ μ {(n : ℝ≥0∞)}) hlaw.map_eq
    rw [Measure.map_apply_of_aemeasurable hlaw.aemeasurable (MeasurableSet.singleton _),
      Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton _)] at heq
    have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(n : ℝ≥0∞)} = {n} := by
      ext k
      simp
    have hpreL : (fun ω ↦ N ω A) ⁻¹' {(n : ℝ≥0∞)} = {ω | N ω A = n} := by
      ext ω
      simp
    rwa [hpre, hpreL] at heq
  rw [measureReal_def, hmap, ← measureReal_def, poissonPMF_eq_poissonMeasure_real_singleton]

private lemma smul_volume_coopAnnulus_eq (p : CRANParameters) {z : ℝ} (hz : 0 ≤ z) :
    let A : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | p.exclRadius ≤ dist x 0 ∧ dist x 0 ≤ p.coopRadius}
    MeasurableSet A ∧
      (z.toNNReal • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) A =
        ENNReal.ofReal (z * p.annulusArea) := by
  intro A
  have hA_eq : A = EuclideanGeometry.annularSector 0 p.exclRadius p.coopRadius 0 (2 * Real.pi) :=
    (EuclideanGeometry.annularSector_two_pi 0 p.exclRadius p.coopRadius 0).symm
  have hA_meas : MeasurableSet A :=
    hA_eq ▸
      EuclideanGeometry.measurableSet_annularSector 0 p.exclRadius p.coopRadius 0 (2 * Real.pi)
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))) A = ENNReal.ofReal p.annulusArea := by
    rw [hA_eq, EuclideanGeometry.volume_annularSector 0 p.exclRadius_pos.le
      p.exclRadius_lt_coopRadius.le (by positivity) le_rfl, p.annulusArea_def]
    congr 1
    ring
  refine ⟨hA_meas, ?_⟩
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, hvol, ENNReal.ofReal_mul hz]
  rfl

/-- Cooperative-set RRH count PMF `rrhCountPMF p nR` equals the probability under the
homogeneous RRH Poisson point process `rrhPointProcessLaw p` that the cooperative annulus
`{x | p.exclRadius ≤ dist x 0 ∧ dist x 0 ≤ p.coopRadius}` contains `nR` RRHs (`main.tex`
eq. (12), lines 322 and 532). -/
theorem rrhCountPMF_eq_rrhPointProcessLaw_annulus (p : CRANParameters) (nR : ℕ) :
    rrhCountPMF p nR =
      (rrhPointProcessLaw p).real
        {ψR | PointConfig.toMeasure ψR
          {x | p.exclRadius ≤ dist x 0 ∧ dist x 0 ≤ p.coopRadius} = nR} := by
  obtain ⟨hA_meas, hΛ⟩ := smul_volume_coopAnnulus_eq p p.lambdaR_pos.le
  rw [← p.rrhMeanCount_def] at hΛ
  have hfin :
      (p.lambdaR.toNNReal • (volume : Measure (EuclideanSpace ℝ (Fin 2))))
        {x | p.exclRadius ≤ dist x 0 ∧ dist x 0 ≤ p.coopRadius} < ∞ := by
    rw [hΛ]
    exact ENNReal.ofReal_lt_top
  rw [isPoissonRandomMeasure_measureReal_eq_poissonPMF
    (isPoissonRandomMeasure_rrhPointProcessLaw p) hA_meas hfin nR, hΛ,
    ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal p.rrhMeanCount_pos.le,
    rrhCountPMF_def]

/-- Cooperative-set user count PMF `userCountPMF p nU` equals the probability under a
homogeneous Poisson point process `poissonConfigMeasure p.lambdaU.toNNReal volume` of
intensity $\lambda_U$ on $\mathbb{R}^2$ that the cooperative annulus
`{x | p.exclRadius ≤ dist x 0 ∧ dist x 0 ≤ p.coopRadius}` contains `nU` users (`main.tex`
eq. (13), lines 323 and 532). -/
theorem userCountPMF_eq_poissonMeasure_annulus (p : CRANParameters) (nU : ℕ) :
    userCountPMF p nU =
      (poissonConfigMeasure p.lambdaU.toNNReal
        (volume : Measure (EuclideanSpace ℝ (Fin 2)))).real
        {ψU | PointConfig.toMeasure ψU
          {x | p.exclRadius ≤ dist x 0 ∧ dist x 0 ≤ p.coopRadius} = nU} := by
  obtain ⟨hA_meas, hΛ⟩ := smul_volume_coopAnnulus_eq p p.lambdaU_pos.le
  rw [← p.userMeanCount_def] at hΛ
  have hfin :
      (p.lambdaU.toNNReal • (volume : Measure (EuclideanSpace ℝ (Fin 2))))
        {x | p.exclRadius ≤ dist x 0 ∧ dist x 0 ≤ p.coopRadius} < ∞ := by
    rw [hΛ]
    exact ENNReal.ofReal_lt_top
  rw [isPoissonRandomMeasure_measureReal_eq_poissonPMF
    (isPoissonRandomMeasure_toMeasure_poissonConfigMeasure p.lambdaU.toNNReal
      (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    hA_meas hfin nU, hΛ, ENNReal.coe_toNNReal_eq_toReal,
    ENNReal.toReal_ofReal p.userMeanCount_pos.le, userCountPMF_def]

/-- When the cooperative annulus `{x | p.exclRadius ≤ dist x 0 ∧ dist x 0 ≤ p.coopRadius}` lies
inside the deployment region `userDeploymentArea p.exclRadius ψR.pts`, the user count under the
conditioned process `userPointProcessLaw p ψR` has exact PMF `userCountPMF p nU`. -/
theorem userCountPMF_eq_userPointProcessLaw_annulus (p : CRANParameters)
    (ψR : PointConfig (EuclideanSpace ℝ (Fin 2)))
    (hsub : {x | p.exclRadius ≤ dist x 0 ∧ dist x 0 ≤ p.coopRadius} ⊆
      userDeploymentArea p.exclRadius ψR.pts) (nU : ℕ) :
    userCountPMF p nU =
      (userPointProcessLaw p ψR).real
        {ψU | PointConfig.toMeasure ψU
          {x | p.exclRadius ≤ dist x 0 ∧ dist x 0 ≤ p.coopRadius} = nU} := by
  obtain ⟨hA_meas, hΛ⟩ := smul_volume_coopAnnulus_eq p p.lambdaU_pos.le
  rw [← p.userMeanCount_def] at hΛ
  have hΛ_res :
      ((p.lambdaU.toNNReal • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).restrict
          (userDeploymentArea p.exclRadius ψR.pts))
        {x | p.exclRadius ≤ dist x 0 ∧ dist x 0 ≤ p.coopRadius} =
      ENNReal.ofReal p.userMeanCount := by
    rw [Measure.restrict_apply hA_meas, Set.inter_eq_left.mpr hsub, hΛ]
  have hfin :
      ((p.lambdaU.toNNReal • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).restrict
          (userDeploymentArea p.exclRadius ψR.pts))
        {x | p.exclRadius ≤ dist x 0 ∧ dist x 0 ≤ p.coopRadius} < ∞ := by
    rw [hΛ_res]
    exact ENNReal.ofReal_lt_top
  rw [isPoissonRandomMeasure_measureReal_eq_poissonPMF
    (isPoissonRandomMeasure_userPointProcessLaw p ψR) hA_meas hfin nU, hΛ_res,
    ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal p.userMeanCount_pos.le,
    userCountPMF_def]

end PoissonPMF

/-! ### SINR Threshold Reformulation and Spectral Efficiency (`main.tex` lines 338, 520) -/

section SpectralEfficiency

/-- Algebraic equivalence between the SINR threshold event $\mathrm{SINR} > \theta$ and the
linear difference event $(P_U - \theta P_{I_1}) - \theta P_{I_2} > \theta N_0$ (`main.tex`
line 520). -/
theorem sinr_gt_iff_sub_pos {P_U P_I1 P_I2 N_0 θ : ℝ} (hden : 0 < P_I1 + P_I2 + N_0) :
    θ < P_U / (P_I1 + P_I2 + N_0) ↔ θ * N_0 < (P_U - θ * P_I1) - θ * P_I2 := by
  rw [lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Specialization of `sinr_gt_iff_sub_pos` to `CRANNetwork.sinr` under the diagonal
inner/outer interference decomposition (`main.tex` lines 292 and 520). -/
theorem CRANNetwork.sinr_gt_iff_diagInterferenceApprox {p : CRANParameters} {nR nU : ℕ}
    (net : CRANNetwork p nR nU) (θ : ℝ)
    (hdiag : net.interferencePower = net.diagInterferenceApprox)
    (hden : 0 < net.interferencePower + p.noisePower) :
    θ < net.sinr ↔
      θ * p.noisePower <
        (net.usefulSignalPower - θ * net.innerInterferenceApprox) -
          θ * net.outerInterferenceApprox := by
  have hden' : 0 < net.innerInterferenceApprox + net.outerInterferenceApprox +
      p.noisePower := by
    rwa [← net.diagInterferenceApprox_eq_inner_add_outer, ← hdiag]
  rw [net.sinr_def, hdiag, net.diagInterferenceApprox_eq_inner_add_outer]
  exact sinr_gt_iff_sub_pos hden'

/-- Spectral efficiency $\mathrm{SE} = \log_2(1 + \mathrm{SINR})$ in $\mathrm{bit/s/Hz}$
(`main.tex` line 338). -/
def spectralEfficiency (sinr : ℝ) : ℝ :=
  Real.logb 2 (1 + sinr)

/-- Definitional unfolding of `spectralEfficiency`. -/
theorem spectralEfficiency_def (sinr : ℝ) :
    spectralEfficiency sinr = Real.logb 2 (1 + sinr) := by rfl

/-- Nonnegativity of `spectralEfficiency` for `0 ≤ sinr`. -/
theorem spectralEfficiency_nonneg {sinr : ℝ} (h : 0 ≤ sinr) :
    0 ≤ spectralEfficiency sinr := by
  rw [spectralEfficiency_def]
  exact Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith)

/-- Strict upper-tail equivalence: $\mathrm{SE} > \theta \iff \mathrm{SINR} > 2^\theta - 1$ for
`0 ≤ sinr`. -/
theorem lt_spectralEfficiency_iff {sinr θ : ℝ} (h : 0 ≤ sinr) :
    θ < spectralEfficiency sinr ↔ (2 : ℝ) ^ θ - 1 < sinr := by
  rw [spectralEfficiency_def, Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by linarith),
    sub_lt_iff_lt_add']

/-- Cumulative equivalence: $\mathrm{SE} \le \theta \iff \mathrm{SINR} \le 2^\theta - 1$ for
`0 ≤ sinr`. -/
theorem spectralEfficiency_le_iff {sinr θ : ℝ} (h : 0 ≤ sinr) :
    spectralEfficiency sinr ≤ θ ↔ sinr ≤ (2 : ℝ) ^ θ - 1 := by
  rw [spectralEfficiency_def, Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by linarith),
    le_sub_iff_add_le']

/-- For any almost-surely nonnegative function $S$ with respect to a measure $P$, the tail
measure $P_{\mathrm{real}}[\mathrm{SE}(S) > \theta]$ equals $P_{\mathrm{real}}[S > 2^\theta - 1]$
(showing $\mathcal{P}(2^\theta - 1)$ is the CCDF of $\mathrm{SE}$, while the CDF is
$1 - \mathcal{P}(2^\theta - 1)$). -/
theorem measureReal_spectralEfficiency_gt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {S : Ω → ℝ} (hS : ∀ᵐ ω ∂P, 0 ≤ S ω) (θ : ℝ) :
    P.real {ω | θ < spectralEfficiency (S ω)} = P.real {ω | (2 : ℝ) ^ θ - 1 < S ω} := by
  simp only [measureReal_def]
  congr 1
  refine measure_congr ?_
  filter_upwards [hS] with ω hω
  exact lt_spectralEfficiency_iff hω

/-- Cumulative distribution identity $\mathbb{P}[\mathrm{SE}(S) \le \theta] =
\mathbb{P}[S \le 2^\theta - 1] = 1 - \mathbb{P}[S > 2^\theta - 1]$ for an almost-surely
nonnegative measurable random variable $S$. -/
theorem measureReal_spectralEfficiency_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {S : Ω → ℝ} (hSm : Measurable S) (hS : ∀ᵐ ω ∂P, 0 ≤ S ω) (θ : ℝ) :
    P.real {ω | spectralEfficiency (S ω) ≤ θ} = 1 - P.real {ω | (2 : ℝ) ^ θ - 1 < S ω} := by
  have heq : {ω | spectralEfficiency (S ω) ≤ θ} =ᵐ[P] {ω | S ω ≤ (2 : ℝ) ^ θ - 1} := by
    filter_upwards [hS] with ω hω
    exact spectralEfficiency_le_iff hω
  have hmeas_le : MeasurableSet {ω | S ω ≤ (2 : ℝ) ^ θ - 1} :=
    measurableSet_le hSm measurable_const
  have hcompl : {ω | S ω ≤ (2 : ℝ) ^ θ - 1}ᶜ = {ω | (2 : ℝ) ^ θ - 1 < S ω} := by
    ext ω
    simp
  have hadd : P {ω | S ω ≤ (2 : ℝ) ^ θ - 1} + P {ω | (2 : ℝ) ^ θ - 1 < S ω} = 1 := by
    rw [← hcompl, measure_add_measure_compl hmeas_le, measure_univ]
  have hadd_real :
      P.real {ω | S ω ≤ (2 : ℝ) ^ θ - 1} + P.real {ω | (2 : ℝ) ^ θ - 1 < S ω} = 1 := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), hadd, ENNReal.toReal_one]
  rw [measureReal_def, measure_congr heq, ← measureReal_def]
  linarith

end SpectralEfficiency

/-! ### Gil–Pelaez Tail Inversion Theorem and Proposition 3 (`main.tex` line 310) -/

section GilPelaez

/-- Gil–Pelaez integrand $\mathrm{Im}\{\phi(t) e^{-j t x}\} t^{-1}$ (`main.tex` eq. (11)). -/
def gilPelaezIntegrand (φ : ℝ → ℂ) (x t : ℝ) : ℝ :=
  (φ t * Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I))).im * t⁻¹

/-- Definitional unfolding of `gilPelaezIntegrand`. -/
theorem gilPelaezIntegrand_def (φ : ℝ → ℂ) (x t : ℝ) :
    gilPelaezIntegrand φ x t =
      (φ t * Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I))).im * t⁻¹ := by rfl

/-- Gil–Pelaez upper-tail functional
$\frac{1}{2} + \frac{1}{\pi}\int_0^\infty \mathrm{Im}\{\phi(t) e^{-j t x}\} t^{-1}\,dt$. -/
def gilPelaezTailProb (φ : ℝ → ℂ) (x : ℝ) : ℝ :=
  1 / 2 + Real.pi⁻¹ * ∫ t in Set.Ioi (0 : ℝ), gilPelaezIntegrand φ x t

/-- Definitional unfolding of `gilPelaezTailProb`. -/
theorem gilPelaezTailProb_def (φ : ℝ → ℂ) (x : ℝ) :
    gilPelaezTailProb φ x =
      1 / 2 + Real.pi⁻¹ * ∫ t in Set.Ioi (0 : ℝ), gilPelaezIntegrand φ x t := by rfl

private lemma gilPelaezIntegrand_charFun_eq_neg (μ : Measure ℝ) (x ω : ℝ) :
    gilPelaezIntegrand (charFun μ) x ω = -(MeasureTheory.gilPelaezIntegrand μ x ω) := by
  rw [gilPelaezIntegrand_def, MeasureTheory.gilPelaezIntegrand_def, mul_comm (charFun μ ω),
    div_eq_mul_inv, neg_mul, neg_neg]

/-- **Gil–Pelaez tail inversion theorem (including jump points)**: for any Borel probability
measure `μ` on `ℝ` and any threshold `x : ℝ`, if `t ↦ Im(charFun μ t * exp (-i t x)) * t⁻¹`
is integrable on `(0, ∞)`, then
`1 / 2 + π⁻¹ * ∫ t in Set.Ioi 0, Im(charFun μ t * exp (-i t x)) * t⁻¹ =
  μ.real (Set.Ioi x) + 2⁻¹ * μ.real {x}`. -/
theorem gilPelaezTailProb_eq_measureReal_Ioi_add_half (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (x : ℝ)
    (hInt : IntegrableOn (gilPelaezIntegrand (charFun μ) x) (Set.Ioi 0)) :
    gilPelaezTailProb (charFun μ) x = μ.real (Set.Ioi x) + 2⁻¹ * μ.real {x} := by
  have hfun : MeasureTheory.gilPelaezIntegrand μ x =
      fun ω ↦ -(gilPelaezIntegrand (charFun μ) x ω) := by
    ext ω
    rw [gilPelaezIntegrand_charFun_eq_neg, neg_neg]
  have hInt_mh : IntegrableOn (MeasureTheory.gilPelaezIntegrand μ x) (Set.Ioi 0) volume := by
    rw [hfun]
    exact hInt.neg
  have hinv := MeasureTheory.gilPelaezIntegral_eq_measureReal_Iio_add_half μ x hInt_mh
  have hint_neg : ∫ t in Set.Ioi (0 : ℝ), gilPelaezIntegrand (charFun μ) x t =
      -∫ ω in Set.Ioi (0 : ℝ), MeasureTheory.gilPelaezIntegrand μ x ω := by
    simp_rw [gilPelaezIntegrand_charFun_eq_neg]
    exact integral_neg _
  have hrel : gilPelaezTailProb (charFun μ) x = 1 - MeasureTheory.gilPelaezIntegral μ x := by
    rw [gilPelaezTailProb_def, MeasureTheory.gilPelaezIntegral_def, hint_neg]
    ring
  have hd1 : Disjoint (Set.Iio x) {x} := Set.disjoint_singleton_right.mpr (lt_irrefl x)
  have hd2 : Disjoint (Set.Iic x) (Set.Ioi x) := Set.Iic_disjoint_Ioi le_rfl
  have hsum : μ.real (Set.Iio x) + μ.real {x} + μ.real (Set.Ioi x) = 1 := by
    rw [← measureReal_union hd1 (measurableSet_singleton x), Set.Iio_union_right,
      ← measureReal_union hd2 measurableSet_Ioi, Set.Iic_union_Ioi, probReal_univ]
  linarith

/-- **Gil–Pelaez tail inversion theorem at continuity points**: for any Borel probability measure
`μ` on `ℝ` and continuity point `x : ℝ` (`μ {x} = 0`), if
`t ↦ Im(charFun μ t * exp (-i t x)) * t⁻¹` is integrable on `(0, ∞)`, then
`μ.real (Set.Ioi x) = 1 / 2 + π⁻¹ * ∫ t in Set.Ioi 0, Im(charFun μ t * exp (-i t x)) * t⁻¹`. -/
theorem gilPelaezTailProb_eq_measureReal_Ioi_of_singleton_zero (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {x : ℝ} (hx : μ {x} = 0)
    (hInt : IntegrableOn (gilPelaezIntegrand (charFun μ) x) (Set.Ioi 0)) :
    gilPelaezTailProb (charFun μ) x = μ.real (Set.Ioi x) := by
  simpa [Measure.real, hx] using gilPelaezTailProb_eq_measureReal_Ioi_add_half μ x hInt

/-- **Gil–Pelaez tail inversion theorem**: for any atomless Borel probability measure `μ` on `ℝ`
(`IsProbabilityMeasure μ`, `NullSingletonClass μ`) and threshold `x : ℝ`, if
`t ↦ Im(charFun μ t * exp (-i t x)) * t⁻¹` is integrable on `(0, ∞)`, then
`μ.real (Set.Ioi x) = 1 / 2 + π⁻¹ * ∫ t in Set.Ioi 0, Im(charFun μ t * exp (-i t x)) * t⁻¹`. -/
theorem gilPelaezTailProb_eq_measureReal_Ioi (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (x : ℝ)
    (hInt : IntegrableOn (gilPelaezIntegrand (charFun μ) x) (Set.Ioi 0)) :
    gilPelaezTailProb (charFun μ) x = μ.real (Set.Ioi x) :=
  gilPelaezTailProb_eq_measureReal_Ioi_of_singleton_zero μ (measure_singleton x) hInt

/-- Characteristic function of the linear difference $X - \theta Y$ for independent random
variables with laws $\mu_1$ and $\mu_2$: $\phi_{X - \theta Y}(t) = \phi_X(t) \phi_Y(-\theta t)$
(`main.tex` eqs. (11) and (29)). -/
theorem charFun_conv_map_neg_mul (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (θ t : ℝ) :
    charFun (μ₁ ∗ (μ₂.map ((-θ) * ·))) t = charFun μ₁ t * charFun μ₂ (-θ * t) := by
  rw [charFun_conv, charFun_map_mul]

/-- If $\mu_1$ is atomless, then $\mu_1 ∗ (\mu_2.\mathrm{map}((-\theta) \cdot))$ is also
atomless, so Gil–Pelaez inversion recovers $\mathbb{P}[X - \theta Y > \theta N_0]$ (`main.tex`
eqs. (11) and (29)). -/
theorem gilPelaezTailProb_conv_map_neg_mul (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [NullSingletonClass μ₁] (θ N₀ : ℝ)
    (hInt : IntegrableOn
      (gilPelaezIntegrand (fun t ↦ charFun μ₁ t * charFun μ₂ (-θ * t)) (θ * N₀)) (Set.Ioi 0)) :
    gilPelaezTailProb (fun t ↦ charFun μ₁ t * charFun μ₂ (-θ * t)) (θ * N₀) =
      (μ₁ ∗ (μ₂.map ((-θ) * ·))).real (Set.Ioi (θ * N₀)) := by
  have _ : IsProbabilityMeasure (μ₂.map ((-θ) * ·)) := by
    refine ⟨?_⟩
    rw [Measure.map_apply (measurable_const_mul (-θ)) MeasurableSet.univ, Set.preimage_univ]
    exact IsProbabilityMeasure.measure_univ
  have _ : NullSingletonClass (μ₁ ∗ (μ₂.map ((-θ) * ·))) :=
    MeasureTheory.nullSingletonClass_conv_left μ₁ (μ₂.map ((-θ) * ·))
  have hcf : (fun t ↦ charFun μ₁ t * charFun μ₂ (-θ * t)) =
      charFun (μ₁ ∗ (μ₂.map ((-θ) * ·))) :=
    funext fun t ↦ (charFun_conv_map_neg_mul μ₁ μ₂ θ t).symm
  rw [hcf]
  exact gilPelaezTailProb_eq_measureReal_Ioi _ (θ * N₀) (hcf ▸ hInt)

/-- Conditional series form of the coverage probability $\mathcal{P}(\theta) =
\sum_{n_U=0}^\infty \sum_{n_R=0}^\infty p(n_R) p(n_U) \mathcal{P}(\theta \mid n_U, n_R)$
(`main.tex` eq. (30)). -/
def coverageProbSeries (p : CRANParameters) (φ_PU' : ℕ → ℕ → ℝ → ℂ)
    (φ_PI2 : ℝ → ℂ) (θ : ℝ) : ℝ :=
  ∑' nU : ℕ, ∑' nR : ℕ,
    rrhCountPMF p nR * userCountPMF p nU *
      gilPelaezTailProb (fun t ↦ φ_PU' nR nU t * φ_PI2 (-θ * t)) (θ * p.noisePower)

/-- Definitional unfolding of `coverageProbSeries`. -/
theorem coverageProbSeries_def (p : CRANParameters) (φ_PU' : ℕ → ℕ → ℝ → ℂ)
    (φ_PI2 : ℝ → ℂ) (θ : ℝ) :
    coverageProbSeries p φ_PU' φ_PI2 θ =
      ∑' nU : ℕ, ∑' nR : ℕ,
        rrhCountPMF p nR * userCountPMF p nU *
          gilPelaezTailProb (fun t ↦ φ_PU' nR nU t * φ_PI2 (-θ * t)) (θ * p.noisePower) := by rfl

/-- Expanded Gil–Pelaez coverage probability formula in Proposition 3 (`main.tex` eq. (11),
line 315):
$\mathcal{P}(\theta) = \frac{1}{2} + \frac{1}{\pi}\sum_{n_U=0}^\infty \sum_{n_R=0}^\infty
p(n_R) p(n_U) \int_0^\infty \mathrm{Im}\{\phi_{P_{U'}}(t \mid n_R, n_U)
\phi_{P_{I_2}}(-\theta t) e^{-j t \theta N_0}\} t^{-1}\,dt$. -/
def coverageProbGP (p : CRANParameters) (φ_PU' : ℕ → ℕ → ℝ → ℂ)
    (φ_PI2 : ℝ → ℂ) (θ : ℝ) : ℝ :=
  1 / 2 + Real.pi⁻¹ * ∑' nU : ℕ, ∑' nR : ℕ,
    rrhCountPMF p nR * userCountPMF p nU *
      ∫ t in Set.Ioi (0 : ℝ),
        gilPelaezIntegrand (fun t ↦ φ_PU' nR nU t * φ_PI2 (-θ * t)) (θ * p.noisePower) t

/-- Definitional unfolding of `coverageProbGP`. -/
theorem coverageProbGP_def (p : CRANParameters) (φ_PU' : ℕ → ℕ → ℝ → ℂ)
    (φ_PI2 : ℝ → ℂ) (θ : ℝ) :
    coverageProbGP p φ_PU' φ_PI2 θ =
      1 / 2 + Real.pi⁻¹ * ∑' nU : ℕ, ∑' nR : ℕ,
        rrhCountPMF p nR * userCountPMF p nU *
          ∫ t in Set.Ioi (0 : ℝ),
            gilPelaezIntegrand (fun t ↦ φ_PU' nR nU t * φ_PI2 (-θ * t))
              (θ * p.noisePower) t := by rfl

/-- **Proposition 3 (`main.tex` line 310)**: equivalence of the conditional deconditioning series
(equation (30)) and the expanded Gil–Pelaez formula (equation (11)) whenever the inner and double
Poisson-weighted frequency-integral series converge. -/
theorem coverageProbSeries_eq_coverageProbGP (p : CRANParameters) (φ_PU' : ℕ → ℕ → ℝ → ℂ)
    (φ_PI2 : ℝ → ℂ) (θ : ℝ)
    (hinner : ∀ nU : ℕ, Summable fun nR : ℕ ↦
      rrhCountPMF p nR * userCountPMF p nU *
        ∫ t in Set.Ioi (0 : ℝ),
          gilPelaezIntegrand (fun t ↦ φ_PU' nR nU t * φ_PI2 (-θ * t)) (θ * p.noisePower) t)
    (houter : Summable fun nU : ℕ ↦ ∑' nR : ℕ,
      rrhCountPMF p nR * userCountPMF p nU *
        ∫ t in Set.Ioi (0 : ℝ),
          gilPelaezIntegrand (fun t ↦ φ_PU' nR nU t * φ_PI2 (-θ * t)) (θ * p.noisePower) t) :
    coverageProbSeries p φ_PU' φ_PI2 θ = coverageProbGP p φ_PU' φ_PI2 θ := by
  let w : ℕ → ℕ → ℝ := fun nU nR ↦ rrhCountPMF p nR * userCountPMF p nU
  let I : ℕ → ℕ → ℝ := fun nU nR ↦ ∫ t in Set.Ioi (0 : ℝ),
    gilPelaezIntegrand (fun t ↦ φ_PU' nR nU t * φ_PI2 (-θ * t)) (θ * p.noisePower) t
  have hw_inner : ∀ nU : ℕ, HasSum (fun nR : ℕ ↦ w nU nR) (userCountPMF p nU) := by
    intro nU
    simpa [w] using (hasSum_rrhCountPMF p).mul_right (userCountPMF p nU)
  have hw_outer : HasSum (fun nU : ℕ ↦ ∑' nR : ℕ, w nU nR) 1 := by
    simpa only [(hw_inner _).tsum_eq] using hasSum_userCountPMF p
  have hterm : ∀ nU nR : ℕ,
      w nU nR * gilPelaezTailProb (fun t ↦ φ_PU' nR nU t * φ_PI2 (-θ * t)) (θ * p.noisePower) =
        w nU nR * (1 / 2) + Real.pi⁻¹ * (w nU nR * I nU nR) := by
    intro nU nR
    rw [gilPelaezTailProb]
    dsimp only [I]
    ring
  have hinner_eq : ∀ nU : ℕ,
      (∑' nR : ℕ, w nU nR *
        gilPelaezTailProb (fun t ↦ φ_PU' nR nU t * φ_PI2 (-θ * t)) (θ * p.noisePower)) =
      (∑' nR : ℕ, w nU nR) * (1 / 2) + Real.pi⁻¹ * (∑' nR : ℕ, w nU nR * I nU nR) := by
    intro nU
    have hs1 : Summable (fun nR : ℕ ↦ w nU nR * (1 / 2)) :=
      (hw_inner nU).summable.mul_right (1 / 2)
    have hs2 : Summable (fun nR : ℕ ↦ Real.pi⁻¹ * (w nU nR * I nU nR)) :=
      (hinner nU).mul_left Real.pi⁻¹
    simp_rw [hterm nU]
    rw [hs1.tsum_add hs2, tsum_mul_right, tsum_mul_left]
  rw [coverageProbSeries, coverageProbGP]
  change (∑' nU : ℕ, ∑' nR : ℕ, w nU nR *
      gilPelaezTailProb (fun t ↦ φ_PU' nR nU t * φ_PI2 (-θ * t)) (θ * p.noisePower)) =
    1 / 2 + Real.pi⁻¹ * ∑' nU : ℕ, ∑' nR : ℕ, w nU nR * I nU nR
  simp_rw [hinner_eq]
  have hs_out1 : Summable (fun nU : ℕ ↦ (∑' nR : ℕ, w nU nR) * (1 / 2)) :=
    hw_outer.summable.mul_right (1 / 2)
  have hs_out2 : Summable (fun nU : ℕ ↦ Real.pi⁻¹ * (∑' nR : ℕ, w nU nR * I nU nR)) :=
    houter.mul_left Real.pi⁻¹
  rw [hs_out1.tsum_add hs_out2, tsum_mul_right, hw_outer.tsum_eq, one_mul, tsum_mul_left]

end GilPelaez

/-! ### Conditional Characteristic Functions in Proposition 4 (`main.tex` line 362) -/

section ConditionalCF

/-- Annulus radial probability density $f_r(r) = \frac{2 r}{r_1^2 - r_0^2}$ for $r \in [r_0, r_1]$
and $0$ otherwise (`main.tex` eq. (31) in Appendix D, line 544). -/
def annulusRadialPDF (r₀ r₁ r : ℝ) : ℝ :=
  if r ∈ Set.Icc r₀ r₁ then 2 * r / (r₁ ^ 2 - r₀ ^ 2) else 0

/-- Definitional unfolding of `annulusRadialPDF`. -/
theorem annulusRadialPDF_def (r₀ r₁ r : ℝ) :
    annulusRadialPDF r₀ r₁ r = if r ∈ Set.Icc r₀ r₁ then 2 * r / (r₁ ^ 2 - r₀ ^ 2) else 0 := by rfl

/-- Nonnegativity of `annulusRadialPDF` for `0 ≤ r₀ < r₁`. -/
theorem annulusRadialPDF_nonneg {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr : r₀ < r₁) (r : ℝ) :
    0 ≤ annulusRadialPDF r₀ r₁ r := by
  unfold annulusRadialPDF
  split_ifs with h
  · have hr_nn : 0 ≤ r := hr₀.trans h.1
    have hden : 0 < r₁ ^ 2 - r₀ ^ 2 := by nlinarith
    positivity
  · exact le_rfl

/-- Measurability of `annulusRadialPDF r₀ r₁`. -/
@[fun_prop]
theorem measurable_annulusRadialPDF (r₀ r₁ : ℝ) : Measurable (annulusRadialPDF r₀ r₁) := by
  have heq : annulusRadialPDF r₀ r₁ =
      (Set.Icc r₀ r₁).indicator (fun r : ℝ ↦ 2 * r / (r₁ ^ 2 - r₀ ^ 2)) := by
    ext r
    simp [annulusRadialPDF, Set.indicator_apply]
  rw [heq]
  exact (by fun_prop : Measurable fun r : ℝ ↦ 2 * r / (r₁ ^ 2 - r₀ ^ 2)).indicator
    measurableSet_Icc

/-- The annulus radial PDF integrates to `1` over `[r₀, r₁]` for `0 ≤ r₀ < r₁`. -/
theorem intervalIntegral_annulusRadialPDF {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr : r₀ < r₁) :
    ∫ r in r₀..r₁, annulusRadialPDF r₀ r₁ r = 1 := by
  have hden : r₁ ^ 2 - r₀ ^ 2 ≠ 0 := by
    have : r₀ ^ 2 < r₁ ^ 2 := by nlinarith
    linarith
  have hcongr : ∫ r in r₀..r₁, annulusRadialPDF r₀ r₁ r =
      ∫ r in r₀..r₁, 2 * r / (r₁ ^ 2 - r₀ ^ 2) := by
    refine intervalIntegral.integral_congr fun r hr_mem ↦ ?_
    rw [Set.uIcc_of_le hr.le] at hr_mem
    simp [annulusRadialPDF, hr_mem]
  rw [hcongr]
  have hint : IntervalIntegrable (fun r : ℝ ↦ 2 * r / (r₁ ^ 2 - r₀ ^ 2)) volume r₀ r₁ :=
    Continuous.intervalIntegrable (by fun_prop) r₀ r₁
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ ↦ r ^ 2 / (r₁ ^ 2 - r₀ ^ 2))
    (fun r _ ↦ by
      have hd := ((hasDerivAt_pow 2 r).div_const (r₁ ^ 2 - r₀ ^ 2))
      refine hd.congr_deriv ?_
      simp [div_eq_mul_inv])
    hint
  rw [hftc]
  field_simp [hden]

/-- Genuine probability measure on `ℝ` for the distance $r \in [r_0, r_1]$ from the centric user
to a uniformly distributed serving RRH in the cooperative annulus $\mathcal{D}(0, r_1) \setminus
\mathcal{D}(0, r_0)$. -/
def annulusRadialMeasure (r₀ r₁ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc r₀ r₁)).withDensity (fun r ↦ ENNReal.ofReal (annulusRadialPDF r₀ r₁ r))

/-- Definitional unfolding of `annulusRadialMeasure`. -/
theorem annulusRadialMeasure_def (r₀ r₁ : ℝ) :
    annulusRadialMeasure r₀ r₁ =
      (volume.restrict (Set.Icc r₀ r₁)).withDensity
        (fun r ↦ ENNReal.ofReal (annulusRadialPDF r₀ r₁ r)) := by rfl

/-- `annulusRadialMeasure r₀ r₁` is a probability measure whenever `0 ≤ r₀ < r₁`. -/
theorem isProbabilityMeasure_annulusRadialMeasure {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr : r₀ < r₁) :
    IsProbabilityMeasure (annulusRadialMeasure r₀ r₁) := by
  refine ⟨?_⟩
  rw [annulusRadialMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnn : ∀ r ∈ Set.Icc r₀ r₁, 0 ≤ annulusRadialPDF r₀ r₁ r :=
    fun r _ ↦ annulusRadialPDF_nonneg hr₀ hr r
  have hint : IntegrableOn (annulusRadialPDF r₀ r₁) (Set.Icc r₀ r₁) volume := by
    refine IntegrableOn.congr_fun
      (f := fun r : ℝ ↦ 2 * r / (r₁ ^ 2 - r₀ ^ 2))
      (Continuous.integrableOn_Icc (by fun_prop))
      (fun r hr_mem ↦ by simp [annulusRadialPDF, hr_mem])
      measurableSet_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Icc hnn),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le,
    intervalIntegral_annulusRadialPDF hr₀ hr, ENNReal.ofReal_one]

/-- Integration against `annulusRadialMeasure r₀ r₁` equals the weighted interval integral over
`r₀..r₁` with density $\frac{2 r}{r_1^2 - r_0^2}$. -/
theorem integral_annulusRadialMeasure {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr : r₀ < r₁)
    {f : ℝ → ℂ} :
    ∫ r, f r ∂annulusRadialMeasure r₀ r₁ =
      ∫ r in r₀..r₁, f r * ((2 * r / (r₁ ^ 2 - r₀ ^ 2) : ℝ) : ℂ) := by
  rw [annulusRadialMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_annulusRadialPDF r₀ r₁).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le]
  refine intervalIntegral.integral_congr fun r hr_mem ↦ ?_
  rw [Set.uIcc_of_le hr.le] at hr_mem
  rw [ENNReal.toReal_ofReal (annulusRadialPDF_nonneg hr₀ hr r)]
  simp [annulusRadialPDF, hr_mem, Complex.real_smul, mul_comm]

/-- Planar-to-polar radial pushforward bridge: the normalized uniform planar Lebesgue measure on
the closed annulus $\{x \in \mathbb{R}^2 \mid r_0 \le \|x\| \le r_1\}$ pushed forward by the
Euclidean distance `x ↦ dist x 0` equals `annulusRadialMeasure r₀ r₁`. -/
theorem map_dist_uniform_annulus_eq_annulusRadialMeasure {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀)
    (hr : r₀ < r₁) :
    ((ENNReal.ofReal (Real.pi * (r₁ ^ 2 - r₀ ^ 2)))⁻¹ •
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        {x : EuclideanSpace ℝ (Fin 2) | r₀ ≤ dist x 0 ∧ dist x 0 ≤ r₁})).map
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ dist x 0) =
      annulusRadialMeasure r₀ r₁ := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x : EuclideanSpace ℝ (Fin 2) | r₀ ≤ dist x 0 ∧ dist x 0 ≤ r₁}
  let area : ℝ := Real.pi * (r₁ ^ 2 - r₀ ^ 2)
  have hden : r₁ ^ 2 - r₀ ^ 2 ≠ 0 := by nlinarith
  have harea_pos : 0 < area := mul_pos Real.pi_pos (by nlinarith)
  have hA_eq : A = EuclideanGeometry.annularSector 0 r₀ r₁ 0 (2 * Real.pi) :=
    (EuclideanGeometry.annularSector_two_pi 0 r₀ r₁ 0).symm
  have hvolA : (volume : Measure (EuclideanSpace ℝ (Fin 2))) A = ENNReal.ofReal area := by
    rw [hA_eq, EuclideanGeometry.volume_annularSector 0 hr₀ hr.le (by positivity) le_rfl]
    congr 1; dsimp only [area]; ring
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (ENNReal.ofReal area)⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict A
  let μ : Measure ℝ := μ₀.map (fun x : EuclideanSpace ℝ (Fin 2) ↦ dist x 0)
  have hdist_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ dist x 0) :=
    (continuous_id.dist continuous_const).measurable
  have hinv_area : (ENNReal.ofReal area)⁻¹ * ENNReal.ofReal area = 1 :=
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr harea_pos).ne' ENNReal.ofReal_ne_top
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.map_apply hdist_meas MeasurableSet.univ, Set.preimage_univ]
    dsimp only [μ₀]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hvolA, hinv_area]
  have _ : IsProbabilityMeasure (annulusRadialMeasure r₀ r₁) :=
    isProbabilityMeasure_annulusRadialMeasure hr₀ hr
  refine Measure.ext_of_Iic μ (annulusRadialMeasure r₀ r₁) fun t ↦ ?_
  have hLHS : μ (Set.Iic t) =
      (ENNReal.ofReal area)⁻¹ *
        (volume : Measure (EuclideanSpace ℝ (Fin 2)))
          ({x : EuclideanSpace ℝ (Fin 2) | dist x 0 ≤ t} ∩ A) := by
    dsimp only [μ, μ₀]
    rw [Measure.map_apply hdist_meas measurableSet_Iic, smul_apply, smul_eq_mul,
      Measure.restrict_apply (hdist_meas measurableSet_Iic)]
    rfl
  have hRHS : annulusRadialMeasure r₀ r₁ (Set.Iic t) =
      ∫⁻ r in Set.Iic t ∩ Set.Icc r₀ r₁, ENNReal.ofReal (annulusRadialPDF r₀ r₁ r) := by
    rw [annulusRadialMeasure_def, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
  rcases lt_or_ge t r₀ with ht_lt | hr₀t
  · have hL_empty : {x : EuclideanSpace ℝ (Fin 2) | dist x 0 ≤ t} ∩ A = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, A]
      rintro ⟨h1, h2, _⟩; linarith
    have hR_empty : Set.Iic t ∩ Set.Icc r₀ r₁ = ∅ := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    rw [hLHS, hL_empty, measure_empty, mul_zero, hRHS, hR_empty, setLIntegral_empty]
  · rcases le_or_gt t r₁ with htr₁ | hr₁t
    · have hL_sec :
          {x : EuclideanSpace ℝ (Fin 2) | dist x 0 ≤ t} ∩ A =
            EuclideanGeometry.annularSector 0 r₀ t 0 (2 * Real.pi) := by
        rw [EuclideanGeometry.annularSector_two_pi]
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, A]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans htr₁⟩⟩
      have hvol_sec :
          (volume : Measure (EuclideanSpace ℝ (Fin 2)))
            (EuclideanGeometry.annularSector 0 r₀ t 0 (2 * Real.pi)) =
            ENNReal.ofReal (Real.pi * (t ^ 2 - r₀ ^ 2)) := by
        rw [EuclideanGeometry.volume_annularSector 0 hr₀ hr₀t (by positivity) le_rfl]
        congr 1; ring
      have hLHS_val : μ (Set.Iic t) = ENNReal.ofReal ((t ^ 2 - r₀ ^ 2) / (r₁ ^ 2 - r₀ ^ 2)) := by
        rw [hLHS, hL_sec, hvol_sec, ← ENNReal.ofReal_inv_of_pos harea_pos,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr harea_pos.le)]
        congr 1; dsimp only [area]; field_simp [Real.pi_ne_zero, hden]
      have hR_Icc : Set.Iic t ∩ Set.Icc r₀ r₁ = Set.Icc r₀ t := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans htr₁⟩⟩
      have hpdf_eq : ∀ r ∈ Set.Icc r₀ t, annulusRadialPDF r₀ r₁ r = 2 * r / (r₁ ^ 2 - r₀ ^ 2) :=
        fun r hr_mem ↦ by simp [annulusRadialPDF_def, hr_mem.1, hr_mem.2.trans htr₁]
      have hint_sub : IntegrableOn (annulusRadialPDF r₀ r₁) (Set.Icc r₀ t) volume :=
        IntegrableOn.congr_fun (Continuous.integrableOn_Icc (by fun_prop))
          (fun r hr_mem ↦ (hpdf_eq r hr_mem).symm) measurableSet_Icc
      have hftc :
          ∫ r in r₀..t, (2 * r / (r₁ ^ 2 - r₀ ^ 2) : ℝ) =
            (t ^ 2 - r₀ ^ 2) / (r₁ ^ 2 - r₀ ^ 2) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun r : ℝ ↦ r ^ 2 / (r₁ ^ 2 - r₀ ^ 2))
          (fun r _ ↦ ((hasDerivAt_pow 2 r).div_const (r₁ ^ 2 - r₀ ^ 2)).congr_deriv
            (by simp [div_eq_mul_inv]))
          (Continuous.intervalIntegrable (by fun_prop) r₀ t)]
        ring
      have hcongr_iv :
          ∫ r in r₀..t, annulusRadialPDF r₀ r₁ r =
            ∫ r in r₀..t, (2 * r / (r₁ ^ 2 - r₀ ^ 2) : ℝ) :=
        intervalIntegral.integral_congr fun r hr_mem ↦
          hpdf_eq r (Set.uIcc_of_le hr₀t ▸ hr_mem)
      rw [hLHS_val, hRHS, hR_Icc,
        ← ofReal_integral_eq_lintegral_ofReal hint_sub
          (ae_of_all _ fun r ↦ annulusRadialPDF_nonneg hr₀ hr r),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr₀t, hcongr_iv, hftc]
    · have hL_full : {x : EuclideanSpace ℝ (Fin 2) | dist x 0 ≤ t} ∩ A = A := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, A]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.trans hr₁t.le, h⟩⟩
      have hR_full : Set.Iic t ∩ Set.Icc r₀ r₁ = Set.Icc r₀ r₁ := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.trans hr₁t.le, h⟩⟩
      have hR_univ :
          ∫⁻ r in Set.Icc r₀ r₁, ENNReal.ofReal (annulusRadialPDF r₀ r₁ r) = 1 := by
        have h1 : annulusRadialMeasure r₀ r₁ Set.univ = 1 := measure_univ
        rwa [annulusRadialMeasure_def, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ] at h1
      rw [hLHS, hL_full, hvolA, hinv_area, hRHS, hR_full, hR_univ]

/-- Per-RRH useful signal power law $\mathrm{Gamma}(M, r^{-\alpha})$ at distance $r > 0$. -/
def usefulLinkLaw (M : ℕ) (α r : ℝ) : Measure ℝ :=
  gammaScaleMeasure M (pathLossPower α r)

/-- Definitional unfolding of `usefulLinkLaw`. -/
theorem usefulLinkLaw_def (M : ℕ) (α r : ℝ) :
    usefulLinkLaw M α r = gammaScaleMeasure M (pathLossPower α r) := by rfl

/-- `usefulLinkLaw M α r` is a probability measure for `1 ≤ M` and `0 < r`. -/
theorem isProbabilityMeasure_usefulLinkLaw {M : ℕ} (hM : 1 ≤ M) {α r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (usefulLinkLaw M α r) :=
  isProbabilityMeasure_gammaScaleMeasure (Nat.cast_pos.mpr (by omega)) (pathLossPower_pos α hr)

/-- `usefulLinkLaw M α r` is atomless for all `M`, `α`, `r`. -/
theorem nullSingletonClass_usefulLinkLaw (M : ℕ) (α r : ℝ) :
    NullSingletonClass (usefulLinkLaw M α r) :=
  nullSingletonClass_gammaScaleMeasure (M : ℝ) (pathLossPower α r)

/-- Rayleigh fading pushforward bridge: under `rayleighFadingLaw M` ($M \ge 1$) at link
distance $r > 0$, the squared channel norm $\|\mathbf{h}\|^2 r^{-\alpha}$ has exact law
`usefulLinkLaw M α r` ($\Gamma(M, r^{-\alpha})$). -/
theorem map_usefulPower_rayleighFadingLaw {M : ℕ} (hM : 1 ≤ M) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    (rayleighFadingLaw M).map (fun h ↦ vecNormSq h * pathLossPower α r) =
      usefulLinkLaw M α r := by
  have hcomp : (fun h : Fin M → ℂ ↦ vecNormSq h * pathLossPower α r) =
      (fun x : ℝ ↦ pathLossPower α r * x) ∘ vecNormSq := by
    ext h
    simp only [Function.comp_apply]
    ring
  have hvec_meas : Measurable (vecNormSq (M := M)) := by
    have hfun : (vecNormSq (M := M)) = fun v : Fin M → ℂ ↦ ∑ k : Fin M, ‖v k‖ ^ 2 := by
      ext v
      exact vecNormSq_def v
    rw [hfun]
    fun_prop
  rw [hcomp, ← Measure.map_map (by fun_prop) hvec_meas, map_norm_sq_vec_rayleighFadingLaw hM,
    gammaScaleMeasure_map_const_mul (pathLossPower_pos α hr), mul_one, ← usefulLinkLaw_def]

/-- Per-RRH useful signal characteristic function $\phi_S(t \mid n_R, n_U, r) =
(1 - j t r^{-\alpha})^{-M}$ (`main.tex` eq. (15)). -/
def usefulLinkCF (M : ℕ) (α r t : ℝ) : ℂ :=
  (1 - Complex.I * (t : ℂ) * ((pathLossPower α r : ℝ) : ℂ)) ^ (-(M : ℂ))

/-- Definitional unfolding of `usefulLinkCF`. -/
theorem usefulLinkCF_def (M : ℕ) (α r t : ℝ) :
    usefulLinkCF M α r t =
      (1 - Complex.I * (t : ℂ) * ((pathLossPower α r : ℝ) : ℂ)) ^ (-(M : ℂ)) := by rfl

/-- Exact match between `charFun (usefulLinkLaw M α r) t` and `usefulLinkCF M α r t` (eq. (15)). -/
theorem charFun_usefulLinkLaw {M : ℕ} (hM : 1 ≤ M) {α r : ℝ} (hr : 0 < r) (t : ℝ) :
    charFun (usefulLinkLaw M α r) t = usefulLinkCF M α r t := by
  rw [usefulLinkLaw, charFun_gammaScaleMeasure (Nat.cast_pos.mpr (by omega))
    (pathLossPower_pos α hr), usefulLinkCF]
  push_cast
  rfl

/-- Single-user interference characteristic function $\phi_V(t \mid n'_R, r) =
(1 - j t r^{-\alpha} s_{n'_R})^{-k_{n'_R}}$ (`main.tex` eq. (17)). -/
def singleInterfUserCF (k s α r t : ℝ) : ℂ :=
  (1 - Complex.I * (t : ℂ) * ((s * pathLossPower α r : ℝ) : ℂ)) ^ (-(k : ℂ))

/-- Definitional unfolding of `singleInterfUserCF`. -/
theorem singleInterfUserCF_def (k s α r t : ℝ) :
    singleInterfUserCF k s α r t =
      (1 - Complex.I * (t : ℂ) * ((s * pathLossPower α r : ℝ) : ℂ)) ^ (-(k : ℂ)) := by rfl

/-- At $t = 0$, `singleInterfUserCF` equals `1`. -/
@[simp]
theorem singleInterfUserCF_zero (k s α r : ℝ) :
    singleInterfUserCF k s α r 0 = 1 := by
  simp [singleInterfUserCF]

/-- Exact match between `charFun (gammaScaleMeasure k (s * pathLossPower α r)) t` and
`singleInterfUserCF k s α r t`. -/
theorem charFun_gammaScaleMeasure_pathLoss {k s α r : ℝ} (hk : 0 < k) (hs : 0 < s) (hr : 0 < r)
    (t : ℝ) :
    charFun (gammaScaleMeasure k (s * pathLossPower α r)) t = singleInterfUserCF k s α r t := by
  rw [charFun_gammaScaleMeasure hk (mul_pos hs (pathLossPower_pos α hr)), singleInterfUserCF]

/-- Norm bound `‖singleInterfUserCF k s α r t‖ ≤ 1` for `0 < k`, `0 < s`, `0 < r`. -/
theorem norm_singleInterfUserCF_le_one {k s α r : ℝ} (hk : 0 < k) (hs : 0 < s) (hr : 0 < r)
    (t : ℝ) :
    ‖singleInterfUserCF k s α r t‖ ≤ 1 := by
  have _ : IsProbabilityMeasure (gammaScaleMeasure k (s * pathLossPower α r)) :=
    isProbabilityMeasure_gammaScaleMeasure hk (mul_pos hs (pathLossPower_pos α hr))
  rw [← charFun_gammaScaleMeasure_pathLoss hk hs hr t]
  exact norm_charFun_le_one t

/-- Genuine probability measure on `ℝ` for the interference from a single co-served user
$j \neq j^*$, obtained by mixing $\mathrm{Gamma}(k_{n'_R}, s_{n'_R} r^{-\alpha})$ over
$n'_R \ge 1$ with conditional distribution $p(n'_R \mid n_R)$. -/
def condInterfPerUserMeasure (p_nR : ℕ → ℝ) (k s : ℕ → ℝ) (α r : ℝ) : Measure ℝ :=
  Measure.sum fun nR' : ℕ ↦
    if nR' = 0 then 0
    else ENNReal.ofReal (p_nR nR') • gammaScaleMeasure (k nR') (s nR' * pathLossPower α r)

/-- Definitional unfolding of `condInterfPerUserMeasure`. -/
theorem condInterfPerUserMeasure_def (p_nR : ℕ → ℝ) (k s : ℕ → ℝ) (α r : ℝ) :
    condInterfPerUserMeasure p_nR k s α r =
      Measure.sum fun nR' : ℕ ↦
        if nR' = 0 then 0
        else ENNReal.ofReal (p_nR nR') • gammaScaleMeasure (k nR') (s nR' * pathLossPower α r) := by
  rfl

/-- `condInterfPerUserMeasure` is a probability measure whenever `p_nR` is a probability
distribution supported on `nR' ≥ 1` and `k nR', s nR' > 0` for `nR' ≥ 1`. -/
theorem isProbabilityMeasure_condInterfPerUserMeasure {p_nR k s : ℕ → ℝ} {α r : ℝ}
    (hr : 0 < r)
    (hp0 : ∀ nR' : ℕ, 1 ≤ nR' → 0 ≤ p_nR nR')
    (hpsum : HasSum (fun nR' : ℕ ↦ if nR' = 0 then 0 else p_nR nR') 1)
    (hk : ∀ nR' : ℕ, 1 ≤ nR' → 0 < k nR')
    (hs : ∀ nR' : ℕ, 1 ≤ nR' → 0 < s nR') :
    IsProbabilityMeasure (condInterfPerUserMeasure p_nR k s α r) := by
  refine ⟨?_⟩
  rw [condInterfPerUserMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ nR' : ℕ,
      (if nR' = 0 then (0 : Measure ℝ) else
        ENNReal.ofReal (p_nR nR') •
          gammaScaleMeasure (k nR') (s nR' * pathLossPower α r)) Set.univ =
      ENNReal.ofReal (if nR' = 0 then 0 else p_nR nR') := by
    intro nR'
    rcases eq_or_ne nR' 0 with rfl | hn
    · simp
    · have h1 : 1 ≤ nR' := Nat.one_le_iff_ne_zero.mpr hn
      have _ : IsProbabilityMeasure (gammaScaleMeasure (k nR') (s nR' * pathLossPower α r)) :=
        isProbabilityMeasure_gammaScaleMeasure (hk nR' h1)
          (mul_pos (hs nR' h1) (pathLossPower_pos α hr))
      simp [hn]
  simp_rw [hterm]
  have hnn : ∀ nR' : ℕ, 0 ≤ if nR' = 0 then 0 else p_nR nR' := by
    intro nR'
    rcases eq_or_ne nR' 0 with rfl | hn
    · simp
    · simp [hn, hp0 nR' (Nat.one_le_iff_ne_zero.mpr hn)]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hpsum.summable, hpsum.tsum_eq, ENNReal.ofReal_one]

/-- Characteristic function of `condInterfPerUserMeasure`, giving the corrected expectation
mixture $\sum_{n'_R = 1}^\infty p(n'_R \mid n_R) \phi_V(t \mid n'_R, r)$. -/
theorem charFun_condInterfPerUserMeasure {p_nR k s : ℕ → ℝ} {α r : ℝ}
    (hr : 0 < r)
    (hp0 : ∀ nR' : ℕ, 1 ≤ nR' → 0 ≤ p_nR nR')
    (hpsum : HasSum (fun nR' : ℕ ↦ if nR' = 0 then 0 else p_nR nR') 1)
    (hk : ∀ nR' : ℕ, 1 ≤ nR' → 0 < k nR')
    (hs : ∀ nR' : ℕ, 1 ≤ nR' → 0 < s nR') (t : ℝ) :
    charFun (condInterfPerUserMeasure p_nR k s α r) t =
      ∑' nR' : ℕ, if nR' = 0 then 0 else p_nR nR' * singleInterfUserCF (k nR') (s nR') α r t := by
  have _ : IsProbabilityMeasure (condInterfPerUserMeasure p_nR k s α r) :=
    isProbabilityMeasure_condInterfPerUserMeasure hr hp0 hpsum hk hs
  have hint : Integrable (fun x : ℝ ↦ Complex.exp (inner ℝ x t * Complex.I))
      (condInterfPerUserMeasure p_nR k s α r) :=
    TauCeti.integrable_exp_inner_mul_I t
  rw [charFun_apply, condInterfPerUserMeasure]
  rw [condInterfPerUserMeasure] at hint
  rw [integral_sum_measure hint]
  refine tsum_congr fun nR' ↦ ?_
  rcases eq_or_ne nR' 0 with rfl | hn
  · simp
  · have h1 : 1 ≤ nR' := Nat.one_le_iff_ne_zero.mpr hn
    rw [ite_eq_right hn, ite_eq_right hn, integral_smul_measure,
      ENNReal.toReal_ofReal (hp0 nR' h1), ← charFun_apply,
      charFun_gammaScaleMeasure_pathLoss (hk nR' h1) (hs nR' h1) hr t, Complex.real_smul]

/-- Genuine probability measure on `ℝ` for the total inner interference $W_i$ generated by one
serving RRH $i \in \mathcal{C}_{j^*}$, obtained by mixing `nU'`-fold convolution powers of the
per-user law `μ_user` against $p(n'_U \mid n_U)$. -/
def condInterfRRHMeasure (p_nU : ℕ → ℝ) (μ_user : Measure ℝ) : Measure ℝ :=
  Measure.sum fun nU' : ℕ ↦ ENNReal.ofReal (p_nU nU') • μ_user.convolutionPower nU'

/-- Definitional unfolding of `condInterfRRHMeasure`. -/
theorem condInterfRRHMeasure_def (p_nU : ℕ → ℝ) (μ_user : Measure ℝ) :
    condInterfRRHMeasure p_nU μ_user =
      Measure.sum fun nU' : ℕ ↦ ENNReal.ofReal (p_nU nU') • μ_user.convolutionPower nU' := by rfl

/-- `condInterfRRHMeasure` is a probability measure whenever `IsProbabilityMeasure μ_user` and
`p_nU` is a nonnegative PMF summing to `1`. -/
theorem isProbabilityMeasure_condInterfRRHMeasure {p_nU : ℕ → ℝ} {μ_user : Measure ℝ}
    [IsProbabilityMeasure μ_user] (hp0 : ∀ nU' : ℕ, 0 ≤ p_nU nU') (hpsum : HasSum p_nU 1) :
    IsProbabilityMeasure (condInterfRRHMeasure p_nU μ_user) := by
  refine ⟨?_⟩
  rw [condInterfRRHMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ nU' : ℕ,
      (ENNReal.ofReal (p_nU nU') • μ_user.convolutionPower nU') Set.univ =
        ENNReal.ofReal (p_nU nU') := by
    intro nU'
    have _ : IsProbabilityMeasure (μ_user.convolutionPower nU') :=
      Measure.isProbabilityMeasure_convolutionPower μ_user nU'
    simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hp0 hpsum.summable, hpsum.tsum_eq, ENNReal.ofReal_one]

/-- Characteristic function of `condInterfRRHMeasure`, giving
$\sum_{n'_U = 0}^\infty p(n'_U \mid n_U) \phi_{\mu_{\mathrm{user}}}(t)^{n'_U}$. -/
theorem charFun_condInterfRRHMeasure {p_nU : ℕ → ℝ} {μ_user : Measure ℝ}
    [IsProbabilityMeasure μ_user] (hp0 : ∀ nU' : ℕ, 0 ≤ p_nU nU') (hpsum : HasSum p_nU 1)
    (t : ℝ) :
    charFun (condInterfRRHMeasure p_nU μ_user) t =
      ∑' nU' : ℕ, p_nU nU' * charFun μ_user t ^ nU' := by
  have _ : IsProbabilityMeasure (condInterfRRHMeasure p_nU μ_user) :=
    isProbabilityMeasure_condInterfRRHMeasure hp0 hpsum
  have hint : Integrable (fun x : ℝ ↦ Complex.exp (inner ℝ x t * Complex.I))
      (condInterfRRHMeasure p_nU μ_user) :=
    TauCeti.integrable_exp_inner_mul_I t
  rw [charFun_apply, condInterfRRHMeasure]
  rw [condInterfRRHMeasure] at hint
  rw [integral_sum_measure hint]
  refine tsum_congr fun nU' ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hp0 nU'), ← charFun_apply,
    Measure.charFun_convolutionPower, Complex.real_smul]

/-- Corrected expectation-mixture formula for $\phi_T(t \mid n_R, n_U, r)$ (`main.tex` eq. (16)
with expectations replacing products):
$\phi_T^{\mathrm{corr}}(t \mid n_R, n_U, r) = \sum_{n'_U = 0}^\infty p(n'_U \mid n_U)
\big[\sum_{n'_R = 1}^\infty p(n'_R \mid n_R) \phi_V(t \mid n'_R, r)\big]^{n'_U}$. -/
def phiTCorr (p_nU p_nR k s : ℕ → ℝ) (α r t : ℝ) : ℂ :=
  ∑' nU' : ℕ, ((p_nU nU' : ℝ) : ℂ) *
    (∑' nR' : ℕ, if nR' = 0 then 0 else ((p_nR nR' : ℝ) : ℂ) *
      singleInterfUserCF (k nR') (s nR') α r t) ^ nU'

/-- Definitional unfolding of `phiTCorr`. -/
theorem phiTCorr_def (p_nU p_nR k s : ℕ → ℝ) (α r t : ℝ) :
    phiTCorr p_nU p_nR k s α r t =
      ∑' nU' : ℕ, ((p_nU nU' : ℝ) : ℂ) *
        (∑' nR' : ℕ, if nR' = 0 then 0 else ((p_nR nR' : ℝ) : ℂ) *
          singleInterfUserCF (k nR') (s nR') α r t) ^ nU' := by rfl

/-- Published product formula for $\phi_T(t \mid n_R, n_U, r)$ in equation (16) (`main.tex`
line 373):
$\prod_{n'_U = 0}^\infty p(n'_U \mid n_U) \big[\prod_{n'_R = 1}^\infty p(n'_R \mid n_R)
\phi_V(t \mid n'_R, r)\big]^{n'_U}$. -/
def phiTPaper (p_nU p_nR k s : ℕ → ℝ) (α r t : ℝ) : ℂ :=
  ∏' nU' : ℕ, ((p_nU nU' : ℝ) : ℂ) *
    (∏' nR' : ℕ, if nR' = 0 then 1 else ((p_nR nR' : ℝ) : ℂ) *
      singleInterfUserCF (k nR') (s nR') α r t) ^ nU'

/-- Definitional unfolding of `phiTPaper`. -/
theorem phiTPaper_def (p_nU p_nR k s : ℕ → ℝ) (α r t : ℝ) :
    phiTPaper p_nU p_nR k s α r t =
      ∏' nU' : ℕ, ((p_nU nU' : ℝ) : ℂ) *
        (∏' nR' : ℕ, if nR' = 0 then 1 else ((p_nR nR' : ℝ) : ℂ) *
          singleInterfUserCF (k nR') (s nR') α r t) ^ nU' := by rfl

/-- Exact agreement between
`charFun (condInterfRRHMeasure p_nU (condInterfPerUserMeasure p_nR k s α r)) t`
and `phiTCorr p_nU p_nR k s α r t`. -/
theorem charFun_condInterfRRHMeasure_eq_phiTCorr {p_nU p_nR k s : ℕ → ℝ} {α r : ℝ}
    (hr : 0 < r)
    (hpU0 : ∀ nU' : ℕ, 0 ≤ p_nU nU') (hpUsum : HasSum p_nU 1)
    (hpR0 : ∀ nR' : ℕ, 1 ≤ nR' → 0 ≤ p_nR nR')
    (hpRsum : HasSum (fun nR' : ℕ ↦ if nR' = 0 then 0 else p_nR nR') 1)
    (hk : ∀ nR' : ℕ, 1 ≤ nR' → 0 < k nR')
    (hs : ∀ nR' : ℕ, 1 ≤ nR' → 0 < s nR') (t : ℝ) :
    charFun (condInterfRRHMeasure p_nU (condInterfPerUserMeasure p_nR k s α r)) t =
      phiTCorr p_nU p_nR k s α r t := by
  have _ : IsProbabilityMeasure (condInterfPerUserMeasure p_nR k s α r) :=
    isProbabilityMeasure_condInterfPerUserMeasure hr hpR0 hpRsum hk hs
  rw [charFun_condInterfRRHMeasure hpU0 hpUsum t,
    charFun_condInterfPerUserMeasure hr hpR0 hpRsum hk hs t, phiTCorr]

/-- Genuine probability law on `ℝ` for the net contribution $P_{U, i} - \theta P_{I_1, i}$ of a
single serving RRH $i \in \mathcal{C}_{j^*}$ at distance $r > 0$ (totalized to $\delta_0$ for
$r \le 0$). -/
def servingRRHNetDiffKernel (M : ℕ) (α θ : ℝ) (μ_I : ℝ → Measure ℝ) (r : ℝ) : Measure ℝ :=
  if 0 < r then usefulLinkLaw M α r ∗ ((μ_I r).map ((-θ) * ·)) else Measure.dirac 0

/-- Definitional unfolding of `servingRRHNetDiffKernel`. -/
theorem servingRRHNetDiffKernel_def (M : ℕ) (α θ : ℝ) (μ_I : ℝ → Measure ℝ) (r : ℝ) :
    servingRRHNetDiffKernel M α θ μ_I r =
      if 0 < r then usefulLinkLaw M α r ∗ ((μ_I r).map ((-θ) * ·))
      else Measure.dirac 0 := by rfl

/-- Radial mixture law for a single serving RRH's net contribution
$P_{U, i} - \theta P_{I_1, i}$. -/
def servingRRHNetDiffMeasure (r₀ r₁ : ℝ) (M : ℕ) (α θ : ℝ) (μ_I : ℝ → Measure ℝ) :
    Measure ℝ :=
  (annulusRadialMeasure r₀ r₁).bind (servingRRHNetDiffKernel M α θ μ_I)

/-- Definitional unfolding of `servingRRHNetDiffMeasure`. -/
theorem servingRRHNetDiffMeasure_def (r₀ r₁ : ℝ) (M : ℕ) (α θ : ℝ) (μ_I : ℝ → Measure ℝ) :
    servingRRHNetDiffMeasure r₀ r₁ M α θ μ_I =
      (annulusRadialMeasure r₀ r₁).bind (servingRRHNetDiffKernel M α θ μ_I) := by rfl

/-- $n_R$-fold independent convolution law for
$P_{U'} = \sum_{i = 1}^{n_R} (P_{U, i} - \theta P_{I_1, i})$ conditioned on
$|\mathcal{C}_{j^*}| = n_R$ (`main.tex` eq. (14)). -/
def condTotalUsefulDiffMeasure (r₀ r₁ : ℝ) (M : ℕ) (α θ : ℝ) (μ_I : ℝ → Measure ℝ) (nR : ℕ) :
    Measure ℝ :=
  (servingRRHNetDiffMeasure r₀ r₁ M α θ μ_I).convolutionPower nR

/-- Definitional unfolding of `condTotalUsefulDiffMeasure`. -/
theorem condTotalUsefulDiffMeasure_def (r₀ r₁ : ℝ) (M : ℕ) (α θ : ℝ) (μ_I : ℝ → Measure ℝ)
    (nR : ℕ) :
    condTotalUsefulDiffMeasure r₀ r₁ M α θ μ_I nR =
      (servingRRHNetDiffMeasure r₀ r₁ M α θ μ_I).convolutionPower nR := by rfl

/-- Characteristic function of `servingRRHNetDiffKernel` for $r > 0$:
$\phi_S(t \mid n_R, n_U, r) \phi_{\mu_I(r)}(-\theta t)$. -/
theorem charFun_servingRRHNetDiffKernel {M : ℕ} (hM : 1 ≤ M) {α r : ℝ} (hr : 0 < r)
    (θ : ℝ) (μ_I : ℝ → Measure ℝ) [IsFiniteMeasure (μ_I r)] (t : ℝ) :
    charFun (servingRRHNetDiffKernel M α θ μ_I r) t =
      usefulLinkCF M α r t * charFun (μ_I r) (-θ * t) := by
  have _ : IsProbabilityMeasure (usefulLinkLaw M α r) := isProbabilityMeasure_usefulLinkLaw hM hr
  have _ : IsFiniteMeasure ((μ_I r).map ((-θ) * ·)) := Measure.isFiniteMeasure_map _ _
  rw [servingRRHNetDiffKernel, ite_eq_left hr, charFun_conv_map_neg_mul,
    charFun_usefulLinkLaw hM hr t]

private lemma measurable_usefulLinkLaw (M : ℕ) (α : ℝ) : Measurable (usefulLinkLaw M α) := by
  have heq : usefulLinkLaw M α =
      (fun p : ℝ × ℝ ↦ gammaMeasure p.1 p.2) ∘ fun r : ℝ ↦ ((M : ℝ), (r ^ (-α))⁻¹) := by
    ext r
    rw [Function.comp_apply, usefulLinkLaw, gammaScaleMeasure_def, pathLossPower_def]
  rw [heq]
  exact TauCeti.Probability.measurable_gammaMeasure.comp (by fun_prop)

private lemma measurable_servingRRHNetDiffKernel {M : ℕ} (hM : 1 ≤ M) (α θ : ℝ)
    {μ_I : ℝ → Measure ℝ} (hμ_meas : Measurable μ_I)
    (hμ_prob : ∀ r : ℝ, IsProbabilityMeasure (μ_I r)) :
    Measurable (servingRRHNetDiffKernel M α θ μ_I) := by
  let uProb : ℝ → ProbabilityMeasure ℝ := fun r ↦
    ⟨if hr : 0 < r then usefulLinkLaw M α r else Measure.dirac 0, by
      split_ifs with hr
      · exact isProbabilityMeasure_usefulLinkLaw hM hr
      · infer_instance⟩
  have huProb : Measurable uProb := by
    refine Measurable.subtype_mk ?_
    exact Measurable.ite measurableSet_Ioi (measurable_usefulLinkLaw M α) measurable_const
  let iProb : ℝ → ProbabilityMeasure ℝ := fun r ↦
    ⟨(μ_I r).map ((-θ) * ·), by
      have _ : IsProbabilityMeasure (μ_I r) := hμ_prob r
      refine ⟨?_⟩
      rw [Measure.map_apply (measurable_const_mul (-θ)) MeasurableSet.univ, Set.preimage_univ]
      exact IsProbabilityMeasure.measure_univ⟩
  have hiProb : Measurable iProb :=
    Measurable.subtype_mk ((Measure.measurable_map _ (measurable_const_mul (-θ))).comp hμ_meas)
  have hconv_meas : Measurable fun r : ℝ ↦ (uProb r : Measure ℝ) ∗ (iProb r : Measure ℝ) := by
    have hprod : Measurable fun p : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦
        (p.1 : Measure ℝ).prod (p.2 : Measure ℝ) :=
      ProbabilityMeasure.measurable_fun_prod
    have hmap : Measurable (Measure.map (fun q : ℝ × ℝ ↦ q.1 + q.2)) :=
      Measure.measurable_map _ measurable_add
    exact hmap.comp (hprod.comp (huProb.prodMk hiProb))
  have hkeq : servingRRHNetDiffKernel M α θ μ_I =
      fun r : ℝ ↦ if 0 < r then (uProb r : Measure ℝ) ∗ (iProb r : Measure ℝ) else
        Measure.dirac 0 := by
    refine funext fun r ↦ ?_
    dsimp only [servingRRHNetDiffKernel, uProb, iProb]
    split_ifs <;> rfl
  rw [hkeq]
  exact Measurable.ite measurableSet_Ioi hconv_meas measurable_const

/-- **Proposition 4 (`main.tex` line 362, eq. (14))**: when `μ_I : ℝ → Measure ℝ`
is a measurable family of probability measures on `ℝ` and `0 < r₀ < r₁`, `1 ≤ M`:
1. `condTotalUsefulDiffMeasure` is a probability measure on `ℝ` for every `nR : ℕ` (and is
   atomless whenever `1 ≤ nR`);
2. its characteristic function equals the $n_R$-th power of the radial integral
   $\big[\int_{r_0}^{r_1} \phi_S(t \mid n_R, n_U, r) \phi_{\mu_I(r)}(-\theta t)
   \frac{2 r}{r_1^2 - r_0^2}\,dr\big]^{n_R}$. -/
theorem charFun_condTotalUsefulDiffMeasure {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    {M : ℕ} (hM : 1 ≤ M) (α θ : ℝ) {μ_I : ℝ → Measure ℝ}
    (hμ_meas : Measurable μ_I) (hμ_prob : ∀ r : ℝ, IsProbabilityMeasure (μ_I r))
    (nR : ℕ) (t : ℝ) :
    IsProbabilityMeasure (condTotalUsefulDiffMeasure r₀ r₁ M α θ μ_I nR) ∧
      (1 ≤ nR → NullSingletonClass (condTotalUsefulDiffMeasure r₀ r₁ M α θ μ_I nR)) ∧
      charFun (condTotalUsefulDiffMeasure r₀ r₁ M α θ μ_I nR) t =
        (∫ r in r₀..r₁, usefulLinkCF M α r t * charFun (μ_I r) (-θ * t) *
          ((2 * r / (r₁ ^ 2 - r₀ ^ 2) : ℝ) : ℂ)) ^ nR := by
  have _ : IsProbabilityMeasure (annulusRadialMeasure r₀ r₁) :=
    isProbabilityMeasure_annulusRadialMeasure hr₀.le hr
  have hK_meas : Measurable (servingRRHNetDiffKernel M α θ μ_I) :=
    measurable_servingRRHNetDiffKernel hM α θ hμ_meas hμ_prob
  have hK_prob : ∀ r : ℝ, IsProbabilityMeasure (servingRRHNetDiffKernel M α θ μ_I r) := by
    intro r
    unfold servingRRHNetDiffKernel
    split_ifs with hr_pos
    · have _ : IsProbabilityMeasure (usefulLinkLaw M α r) :=
        isProbabilityMeasure_usefulLinkLaw hM hr_pos
      have _ : IsProbabilityMeasure (μ_I r) := hμ_prob r
      have _ : IsProbabilityMeasure ((μ_I r).map ((-θ) * ·)) := by
        refine ⟨?_⟩
        rw [Measure.map_apply (measurable_const_mul (-θ)) MeasurableSet.univ, Set.preimage_univ]
        exact IsProbabilityMeasure.measure_univ
      infer_instance
    · infer_instance
  have hsingle_prob : IsProbabilityMeasure (servingRRHNetDiffMeasure r₀ r₁ M α θ μ_I) :=
    MeasureTheory.isProbabilityMeasure_bind hK_meas.aemeasurable (ae_of_all _ hK_prob)
  have hae_Icc : ∀ᵐ r ∂annulusRadialMeasure r₀ r₁, r ∈ Set.Icc r₀ r₁ := by
    rw [ae_iff]
    change (annulusRadialMeasure r₀ r₁) (Set.Icc r₀ r₁)ᶜ = 0
    rw [annulusRadialMeasure, withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self]
    exact setLIntegral_empty _
  have hsingle_null : NullSingletonClass (servingRRHNetDiffMeasure r₀ r₁ M α θ μ_I) := by
    refine ⟨fun x ↦ ?_⟩
    rw [servingRRHNetDiffMeasure,
      Measure.bind_apply (measurableSet_singleton x) hK_meas.aemeasurable]
    refine (lintegral_eq_zero_iff
      ((Measure.measurable_coe (measurableSet_singleton x)).comp hK_meas)).mpr ?_
    filter_upwards [hae_Icc] with r hr_mem
    have hr_pos : 0 < r := hr₀.trans_le hr_mem.1
    dsimp only [Function.comp_apply, Pi.zero_apply]
    rw [servingRRHNetDiffKernel_def, ite_eq_left hr_pos]
    have _ : IsProbabilityMeasure (usefulLinkLaw M α r) :=
      isProbabilityMeasure_usefulLinkLaw hM hr_pos
    have _ : NullSingletonClass (usefulLinkLaw M α r) := nullSingletonClass_usefulLinkLaw M α r
    have _ : IsProbabilityMeasure (μ_I r) := hμ_prob r
    have _ : IsFiniteMeasure ((μ_I r).map ((-θ) * ·)) := Measure.isFiniteMeasure_map _ _
    have _ : NullSingletonClass (usefulLinkLaw M α r ∗ ((μ_I r).map ((-θ) * ·))) :=
      MeasureTheory.nullSingletonClass_conv_left _ _
    exact measure_singleton x
  have hsingle_cf : charFun (servingRRHNetDiffMeasure r₀ r₁ M α θ μ_I) t =
      ∫ r in r₀..r₁, usefulLinkCF M α r t * charFun (μ_I r) (-θ * t) *
        ((2 * r / (r₁ ^ 2 - r₀ ^ 2) : ℝ) : ℂ) := by
    have _ : IsProbabilityMeasure
        ((annulusRadialMeasure r₀ r₁).bind (servingRRHNetDiffKernel M α θ μ_I)) := hsingle_prob
    rw [servingRRHNetDiffMeasure, Measure.charFun_bind _ hK_meas.aemeasurable t]
    have hae_cf :
        (fun r : ℝ ↦ charFun (servingRRHNetDiffKernel M α θ μ_I r) t) =ᵐ[annulusRadialMeasure r₀ r₁]
        fun r : ℝ ↦ usefulLinkCF M α r t * charFun (μ_I r) (-θ * t) := by
      filter_upwards [hae_Icc] with r hr_mem
      have _ : IsProbabilityMeasure (μ_I r) := hμ_prob r
      exact charFun_servingRRHNetDiffKernel hM (hr₀.trans_le hr_mem.1) θ μ_I t
    rw [integral_congr_ae hae_cf]
    exact integral_annulusRadialMeasure hr₀.le hr
  refine ⟨Measure.isProbabilityMeasure_convolutionPower _ nR, ?_, ?_⟩
  · intro hnR
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : nR ≠ 0)
    rw [condTotalUsefulDiffMeasure, Measure.convolutionPower_succ]
    exact MeasureTheory.nullSingletonClass_conv_right _ _
  · rw [condTotalUsefulDiffMeasure, Measure.charFun_convolutionPower, hsingle_cf]

end ConditionalCF

end Papers.arxiv_2104_06807

end
